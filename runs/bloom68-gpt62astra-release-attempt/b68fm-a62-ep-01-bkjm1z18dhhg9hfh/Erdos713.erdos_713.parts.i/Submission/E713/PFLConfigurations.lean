import Submission.E713.PFLCut
import Submission.E713.PFLFibers

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Cut the indexed packing, then restrict all the pre-cut fiber bounds. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PFL
variable {V : Type} [Fintype V] (G : SimpleGraph V) (a : ℕ)

lemma kept_cap (c : V → Fin 5) : EntryCap (entries G a c) (Nat.card V)
    ((min a (umax G))^2) ((umax G)^2) (2*Dmax G*umax G) := by
  constructor
  · exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  · exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  · exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  · intro v u
    exact (num_sub (q := fun i : Raw G a ↦ i.t.x = v ∧ i.t.z = u) (fun _ h ↦ h)).trans
      (rows_bound _ _ _ Raw.xz_mem Raw.xz_low v u)
  · intro v u
    exact (num_sub (q := fun i : Raw G a ↦ i.t.y = v ∧ i.t.z = u) (fun _ h ↦ h)).trans
      (rows_bound _ _ _ Raw.yz_mem Raw.yz_low v u)
  · intro v u
    exact (num_sub (q := fun i : Raw G a ↦ i.t.x = v ∧ i.t.y = u) (fun _ h ↦ h)).trans
      (rows_bound _ _ _ Raw.xy_mem (fun i ↦ code_le_u G (p := (i.t.x,i.t.y)) i.wedge.ne) v u)
  · intro v u
    apply (num_sub (q := fun i : Raw G a ↦ (i.q.1 = v ∨ i.q.2 = v) ∧ u ∈ i.t.points) ?_).trans
      (resource_bound v u)
    rintro i ⟨⟨_,e,he⟩,hv⟩
    constructor
    · cases e
      · exact Or.inl he
      · exact Or.inr he
    · simp only [Triple.points, mem_insert, mem_singleton]
      exact hv.imp Eq.symm (Or.imp Eq.symm Eq.symm)

/-- Only the certificate is cut. The paired estimate will still run on `G` itself. -/
theorem cut_entries (cut : CutLemma) : ∃ c : V → Fin 5,
    flux G a ≤ (12*5^8) * Nat.card (Kept G a c) ∧
    EntryCap (entries G a c) (Nat.card V) ((min a (umax G))^2) ((umax G)^2) (2*Dmax G*umax G) := by
  obtain ⟨c,hc⟩ := cut (prescribe (G := G) (a := a)) consistent
  refine ⟨c,?_,kept_cap G a c⟩
  rw [Nat.mul_assoc]
  exact (flux_le_raw G a).trans (Nat.mul_le_mul_left 12 hc)

end Erdos713Partial.Prism.PFL
