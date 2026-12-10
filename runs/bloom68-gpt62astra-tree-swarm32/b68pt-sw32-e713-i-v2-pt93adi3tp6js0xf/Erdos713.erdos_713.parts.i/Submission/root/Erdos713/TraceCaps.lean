import Submission.Erdos713.PathCore

/-! Exact finite capacity of the pre-mate core and the combined original mark pool. -/

namespace E713.Pattern

/-- A core slot is either a role, a role's mate, or one of four sites in a gate. -/
def coreSlotEquiv (F : E713.Pattern) (k : ℕ) :
    Core F k ≃ F.Role ⊕ F.Role ⊕ (F.IEdge × Fin k × Cell) where
  toFun
    | .role r => .inl r
    | .mate r => .inr (.inl r)
    | .atCell e j c => .inr (.inr (e,j,c))
  invFun
    | .inl r => .role r
    | .inr (.inl r) => .mate r
    | .inr (.inr (e,j,c)) => .atCell e j c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with r | r | ⟨e,j,c⟩ <;> rfl

theorem card_coreSlots (F : E713.Pattern) (k : ℕ) :
    Fintype.card (Core F k) = 2 * Fintype.card F.Role + F.edgeCount * (4*k) := by
  have hc : Fintype.card Cell = 4 := by decide
  rw [Fintype.card_congr (coreSlotEquiv F k)]
  simp only [Fintype.card_sum, Fintype.card_prod, IEdge, Fintype.card_fin, hc]
  ring

end E713.Pattern

namespace E713.PPath

open Pattern

variable {F : Pattern} {k : ℕ} {V W : Type*}

/-- The labels used before mate selection leave room for one new mate per role
within the exact abstract core size. No label injectivity is presumed. -/
theorem preMateSet_card_add_role [DecidableEq V] (ι : V ↪ W) (R : F.Role → V)
    (r : F.IEdge → Trace k V) :
    (preMateSet ι R r).card + Fintype.card F.Role ≤ Fintype.card (Core F k) := by
  have hc : ∀ e, (coreSet (r e)).card ≤ 4*k := by
    intro e
    have h := Finset.card_image_le (f := locals (r e)) (s := Finset.univ)
    simpa only [coreSet, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      show Fintype.card Cell = 4 by decide, Nat.mul_comm k 4] using h
  have hsum := Finset.card_biUnion_le_card_mul Finset.univ (fun e ↦ coreSet (r e))
    (4*k) (fun e _ ↦ hc e)
  have hr := Finset.card_image_le (f := R) (s := Finset.univ)
  have hU := Finset.card_union_le (Finset.univ.image R)
    (Finset.univ.biUnion fun e ↦ coreSet (r e))
  rw [card_coreSlots, preMateSet, Finset.card_map]
  have he : (Finset.univ : Finset F.IEdge).card = F.edgeCount := by simp [IEdge]
  rw [he] at hsum
  rw [Finset.card_univ] at hr
  omega

/-- Bound the number of all mark labels by the number of gates times a single
gate's pool bound, irrespective of overlaps. -/
theorem allMarkSet_card_le [DecidableEq W] (marks : V → V → Finset W)
    (r : F.IEdge → Trace k V) (B : ℕ)
    (h : ∀ e j, (mr marks (r e j)).card ≤ B) :
    (Finset.univ.biUnion (fun e ↦ markSet marks (r e))).card ≤ F.edgeCount*(k*B) := by
  have hp (e : F.IEdge) : (markSet marks (r e)).card ≤ k*B := by
    simpa only [markSet, Finset.card_univ, Fintype.card_fin] using
      Finset.card_biUnion_le_card_mul Finset.univ (fun j ↦ mr marks (r e j)) B (fun j _ ↦ h e j)
  simpa only [Finset.card_univ, IEdge, Fintype.card_fin] using
    Finset.card_biUnion_le_card_mul Finset.univ (fun e ↦ markSet marks (r e)) (k*B) (fun e _ ↦ hp e)

end E713.PPath
