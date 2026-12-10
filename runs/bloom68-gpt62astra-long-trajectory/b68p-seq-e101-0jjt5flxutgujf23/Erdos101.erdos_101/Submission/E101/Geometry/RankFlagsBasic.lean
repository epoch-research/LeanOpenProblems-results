import Submission.E101.Geometry.Basic
import Submission.E101.Geometry.RankBillBoard
import Submission.E101.Sweep.Events

/-!
# A physical wire-vertex bill on the padded rank board

The flags are pairs of an actual label and a physical point, not pairs of
ranks or designated rows. Distinct partners at the same vertex on the same
wire generate just one flag. Different wires there still pay separately.
The address is total even at vertices which are not hits of either bank.
-/

namespace E101
noncomputable section
open Finset RankBill
open scoped Classical

variable {W R : Type*} [Fintype W] {n m : ℕ} {aLo aHi bLo bHi : ℝ}

namespace FourDiagram
variable (D : FourDiagram W R)

/-- The point of the named physical wire at real time `t`. -/
def wirePoint (w : W) (t : ℝ) : ℝ × ℝ := (t, D.vel w * t + D.off w)

/-- Image, not sum, over ordered pairs: a contact with three partners on `w`
produces just one `(w,z)`. Unequal velocities give a unique intersection. -/
def vertexFlags : Finset (W × (ℝ × ℝ)) :=
  (univ : Finset W).offDiag.image fun p => (p.1, Sweep.vertex D.vel D.off p.1 p.2)

theorem card_vertexFlags_le : D.vertexFlags.card ≤ Fintype.card W * (Fintype.card W - 1) :=
  (card_image_le (s := (univ : Finset W).offDiag)).trans_eq (by rw [offDiag_card, card_univ, Nat.mul_sub_one])

/-- Exact incidence test, including undesignated vertices. -/
theorem mem_vertexFlags {w : W} {z : ℝ × ℝ} : (w,z) ∈ D.vertexFlags ↔
    D.wirePoint w z.1 = z ∧ ∃ v ≠ w, D.wirePoint v z.1 = z := by
  constructor
  · rintro hf
    obtain ⟨⟨x,v⟩, h, he⟩ := mem_image.mp hf
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hn := D.vel_inj.ne (mem_offDiag.mp h).2.2
    refine ⟨rfl, v, (mem_offDiag.mp h).2.2.symm, Prod.ext rfl ?_⟩
    have ht := div_mul_cancel₀ (D.off v - D.off x) (sub_ne_zero.mpr hn)
    dsimp [Sweep.vertex, wirePoint]
    linear_combination -ht
  · rintro ⟨hw,v,hv,he⟩
    have ht : (D.off v - D.off w) / (D.vel w - D.vel v) = z.1 := by
      apply (div_eq_iff (sub_ne_zero.mpr (D.vel_inj.ne hv.symm))).2
      have h₁ := congrArg Prod.snd hw
      have h₂ := congrArg Prod.snd he
      dsimp only [wirePoint] at h₁ h₂
      linear_combination h₂ - h₁
    exact mem_image.mpr ⟨(w,v), mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hv.symm⟩,
      Prod.ext rfl (by simpa only [Sweep.vertex,ht,wirePoint] using hw)⟩

/-- Every slot of a true fourfold is an actual flag at the recorded point. -/
theorem slot_mem_vertexFlags (r : R) (j : Fin 4) : (D.slot r j, D.pos r) ∈ D.vertexFlags := by
  have hit (i : Fin 4) : D.wirePoint (D.slot r i) (D.pos r).1 = D.pos r :=
    Prod.ext rfl (D.on_wire r i)
  obtain ⟨i,hi⟩ := exists_ne j
  exact D.mem_vertexFlags.mpr ⟨hit j, D.slot r i, (D.slot r).injective.ne hi, hit i⟩

variable (A : WireBank n aLo aHi) (B : WireBank m bLo bHi) (o : ℕ × ℕ)

/-- One token per physical flag, placed at the very same shifted upper-knot
address as the rank source. This counts a fiber, not the image of the fiber. -/
def flagBill (p : ℕ × ℕ) : ℕ :=
  (D.vertexFlags.filter fun f => o + A.knotAddress B f.2 = p).card

def flagsIn (H : Rect) : Finset (W × (ℝ × ℝ)) :=
  D.vertexFlags.filter fun f => o + A.knotAddress B f.2 ∈ H.cells

/-- The part of the top bill paid by **this** wire. -/
def wireFlagsIn (H : Rect) (w : W) : Finset (W × (ℝ × ℝ)) :=
  (D.flagsIn A B o H).filter fun f => f.1 = w

@[simp] theorem mem_wireFlagsIn {H : Rect} {w : W} {f : W × (ℝ × ℝ)} :
    f ∈ D.wireFlagsIn A B o H w ↔ f ∈ D.vertexFlags ∧ o + A.knotAddress B f.2 ∈ H.cells ∧ f.1 = w := by
  simp only [wireFlagsIn,flagsIn,mem_filter,and_assoc]

theorem mass_flagBill (H : Rect) : H.mass (D.flagBill A B o) = (D.flagsIn A B o H).card :=
  sum_card_fiberwise_eq_card_filter ..

theorem mass_flagBill_le (H : Rect) : H.mass (D.flagBill A B o) ≤
    Fintype.card W * (Fintype.card W - 1) := by
  rw [D.mass_flagBill]; exact (card_filter_le ..).trans D.card_vertexFlags_le

/-- On a board containing the two shifted knot ranges no flags are lost to
padding, including flags with a zero weak count in either bank. -/
theorem mass_flagBill_padded {P : ℕ} (hx : o.1+n < P) (hy : o.2+m < P) :
    (Rect.square 0 0 P).mass (D.flagBill A B o) = D.vertexFlags.card := by
  rw [D.mass_flagBill]
  apply congrArg Finset.card (filter_eq_self.mpr ?_)
  intro f _
  have hi := (A.upperKnot f.2).isLt
  have hj := (B.upperKnot f.2).isLt
  simp only [Rect.mem_cells, Rect.square, zero_add, Prod.fst_add, Prod.snd_add, WireBank.knotAddress]; omega

theorem sum_wireFlagsIn_le (H : Rect) (used : Finset W) :
    ∑ w ∈ used, (D.wireFlagsIn A B o H w).card ≤ H.mass (D.flagBill A B o) := by
  rw [D.mass_flagBill]
  exact (sum_card_fiberwise_eq_card_filter _ used Prod.fst).le.trans (card_filter_le ..)

end FourDiagram

namespace WireBank
variable (P : WireBank n aLo aHi) (D : FourDiagram W R)

/-- Bank labels are original physical lines; neither surjectivity nor a choice
of within-bank rank order is required. -/
structure InDiagram where
  label : Fin (n+1) ↪ W
  vel_eq : ∀ i, D.vel (label i) = P.slope i
  off_eq : ∀ i, D.off (label i) = P.offset i

variable {P D} (I : P.InDiagram D)

theorem InDiagram.height_eq (i : Fin (n+1)) (t : ℝ) :
    P.height i t = (D.wirePoint (I.label i) t).2 := by
  simp only [height, FourDiagram.wirePoint, I.vel_eq, I.off_eq, add_comm]

include I in
/-- The fourfold cap applies to all ties in a realized bank, also away
from designated rows. The injection matters here. -/
theorem InDiagram.card_tied_le (z : ℝ × ℝ) : (univ.filter fun i => P.height i z.1 = z.2).card ≤ 4 := by
  apply le_trans _ (D.cap z.1 z.2)
  apply card_le_card_of_injOn I.label _ I.label.injective.injOn
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (I.height_eq i z.1).symm.trans (mem_filter.mp hi).2⟩

end WireBank
end
end E101
