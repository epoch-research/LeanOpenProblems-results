import Submission.E713.PPNCut
import Submission.E713.PPNFibers
import Submission.E713.PFLFibers

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Restrict the pre-cut bounds to the surviving indexed entries. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PPN
open PFL (Triple)
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s L : ℕ} {B : Finset (Book V)}

theorem kept_cap (P : Packing G s B) (hs : 4 ≤ s) (c : V → Fin 5) :
    EntryCap (entries (L := L) P hs c) (Nat.card V) L L s := by
  constructor
  · exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  · exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  · exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  · intro v u
    exact (PFL.num_sub (q := fun i : Raw B L ↦ i.t.x = v ∧ i.t.z = u) (fun _ h ↦ h)).trans
      (pair_cap _ _ Raw.xz_mem v u)
  · intro v u
    exact (PFL.num_sub (q := fun i : Raw B L ↦ i.t.y = v ∧ i.t.z = u) (fun _ h ↦ h)).trans
      (pair_cap _ _ Raw.yz_mem v u)
  · intro v u
    exact (PFL.num_sub (q := fun i : Raw B L ↦ i.t.x = v ∧ i.t.y = u) (fun _ h ↦ h)).trans
      (pair_cap _ _ Raw.xy_mem v u)
  · intro v u
    apply (PFL.num_sub (q := fun i : Raw B L ↦ (i.book.left = v ∨ i.book.right = v) ∧ u ∈ i.t.points) ?_).trans
      (resource_cap P v u)
    rintro i ⟨⟨_,e,he⟩,hv⟩
    constructor
    · cases e; exacts [Or.inl he,Or.inr he]
    · simp only [Triple.points,mem_insert,mem_singleton]
      exact hv.imp Eq.symm (Or.imp Eq.symm Eq.symm)

theorem cut_entries (cut : CutLemma) (P : Packing G s B) (free : J.Free G) (hs : 4 ≤ s)
    {d : ℕ} (hd : 0 < d) (hD : Dmax G ≤ d*s) :
    let L := 254000000 * d
    ∃ c : V → Fin 5, B.card*s^2 ≤ (48*5^8)*Nat.card (Kept B L c) ∧
      EntryCap (entries (L := L) P hs c) (Nat.card V) L L s := by
  intro L
  obtain ⟨c,hc⟩ := cut (prescribe (B := B) (L := L)) (consistent P hs)
  exact ⟨c,(raw_lower P free hs hd hD).trans ((Nat.mul_le_mul_left 48 hc).trans_eq (Nat.mul_assoc ..).symm),
    kept_cap P hs c⟩

end Erdos713Partial.Prism.PPN
