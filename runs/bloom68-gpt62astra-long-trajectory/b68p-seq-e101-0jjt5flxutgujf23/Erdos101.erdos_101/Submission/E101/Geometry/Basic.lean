import Mathlib

/-! Finite true fourfolds with names. `pos` and all the names, not merely the
six pairs in each row, are kept by every crop and every change of chart. -/
namespace E101

open Finset
noncomputable section

/-- Wires in implicit abscissa/ordinate coordinates `(v,h)` are drawn as
`y=v*t+h`. Both finite kinds of names can be recoded independently. -/
structure FourDiagram (W R : Type*) [Fintype W] where
  vel : W → ℝ
  off : W → ℝ
  pos : R → ℝ × ℝ
  slot : R → Fin 4 ↪ W
  pos_inj : Function.Injective pos
  vel_inj : Function.Injective vel
  on_wire : ∀ r j, vel (slot r j) * (pos r).1 + off (slot r j) = (pos r).2
  cap : ∀ t y : ℝ, (Finset.univ.filter (fun w => vel w * t + off w = y)).card ≤ 4

namespace FourDiagram
variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

/-- Distinct true sites sharing two wires would have the same two coordinates. -/
theorem eq_of_two {p q : R} {a b c d : Fin 4} (hab : a ≠ b)
    (hac : D.slot p a = D.slot q c) (hbd : D.slot p b = D.slot q d) : p = q := by
  apply D.pos_inj
  have e1 := D.on_wire p a
  have e2 := D.on_wire p b
  have e3 := D.on_wire q c
  have e4 := D.on_wire q d
  rw [← hac] at e3
  rw [← hbd] at e4
  have h0 : (D.vel (D.slot p a) - D.vel (D.slot p b)) * ((D.pos p).1 - (D.pos q).1) = 0 := by
    linear_combination e1 - e2 - e3 + e4
  have ht := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
    (sub_ne_zero.mpr (D.vel_inj.ne ((D.slot p).injective.ne hab))))
  exact Prod.ext ht (by rwa [← e1, ht])

theorem pair_inj (a b : Fin 4) (hab : a ≠ b) :
    Function.Injective (fun r => (D.slot r a, D.slot r b)) := by
  intro p q he
  exact D.eq_of_two hab (congrArg Prod.fst he) (congrArg Prod.snd he)

/-- Restrict rows and wires jointly, keeping every witness of every retained row. -/
def crop (b : Finset W) (s : Finset R) (hs : ∀ r ∈ s, ∀ j, D.slot r j ∈ b) : FourDiagram b s where
  vel i := D.vel i.val
  off i := D.off i.val
  pos p := D.pos p.val
  slot p := ⟨fun j => ⟨D.slot p.val j, hs p.val p.property j⟩,
    fun _ _ e => (D.slot p.val).injective (congrArg Subtype.val e)⟩
  pos_inj := D.pos_inj.comp Subtype.val_injective
  vel_inj := D.vel_inj.comp Subtype.val_injective
  on_wire p := D.on_wire p.val
  cap t y := by
    classical
    let src := (univ : Finset b).filter fun w => D.vel w.val * t + D.off w.val = y
    let dst := (univ : Finset W).filter fun w => D.vel w * t + D.off w = y
    have hmap : Set.MapsTo Subtype.val (src : Set b) (dst : Set W) := by
      intro x hx
      simp_all [src, dst]
    exact (card_le_card_of_injOn _ hmap Subtype.val_injective.injOn).trans (D.cap t y)

/-- Row order may vary between rows (e.g. sorting the two witnesses by velocity). -/
def permute (f : R → Equiv.Perm (Fin 4)) : FourDiagram W R where
  __ := D
  slot p := (f p).toEmbedding.trans (D.slot p)
  on_wire p j := D.on_wire p (f p j)

end FourDiagram
end
end E101
